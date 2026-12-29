import argparse, concurrent.futures, fcntl, math, os, pathlib, re, subprocess, sys, tempfile
os.environ.setdefault("DREAM_VERIFY", "0")

PROGRAMS = pathlib.Path(__file__).resolve().parent / "programs"
ROOT = PROGRAMS.parent.parent
FRAMES = {
    "entities": 200, "particles": 100, "draw_list": 100, "scripts": 300, "collisions": 100, "rigid_bodies": 300, "crowd": 100,
    "skeletons": 100, "paths": 60, "terrain": 60, "voices": 60, "snapshots": 60, "saves": 60, "frame_cores": 100,
    "blocks": 60, "loot": 60, "flow": 60, "replicas": 60, "savegame": 60,
}
ON_ALL_CORES = {"frame_cores"}
EVENTS = ["instructions:u", "cycles:u", "page-faults"]
LANGUAGES = ["dream", "clang", "rustc"]


def builds(name, out, dream, cpu):
    dream_cpu = [] if cpu == "x86-64-v3" else [f"--cpu={cpu}"]
    return {
        "dream": [dream, "build", "-O", "--no-cache", *dream_cpu, f"{name}.dream", "-o", f"{out}/{name}-dream"],
        "clang": ["clang", "-O3", f"-march={cpu}", "-ffp-contract=off", "-pthread", f"{name}.c", "-lm", "-o", f"{out}/{name}-clang"],
        "rustc": ["rustc", "--edition=2024", "-Copt-level=3", "-Ccodegen-units=1", f"-Ctarget-cpu={cpu}", f"{name}.rs", "-o", f"{out}/{name}-rustc"],
    }


def compile_all(names, out, dream, cpu):
    jobs = [job for name in names for job in builds(name, out, dream, cpu).values()]
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for job, done in zip(jobs, pool.map(lambda j: subprocess.run(j, cwd=PROGRAMS, capture_output=True, text=True), jobs)):
            if done.returncode:
                sys.exit(f"{' '.join(job)}\n{done.stdout}{done.stderr}")


def counts():
    try:
        return subprocess.run(["perf", "stat", "-x,", "-e", ",".join(EVENTS), "true"], capture_output=True).returncode == 0
    except FileNotFoundError:
        return False


def counted(program, frames, core, counting):
    with tempfile.NamedTemporaryFile("r") as told:
        pin = [] if core == "all" else ["taskset", "-c", core]
        counter = ["perf", "stat", "-x,", "-o", told.name, "-e", ",".join(EVENTS)] if counting else []
        command = [*pin, *counter, program, str(frames), "times"]
        child = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        text, times = child.communicate()
        if child.returncode:
            sys.exit(f"{program} {frames}: exit {child.returncode}\n{times}")
        numbers = [int(line.split(",")[0]) for line in told.read().splitlines() if line[:1].isdigit()]
    spent = re.search(r"mean (\d+) worst (\d+)", times)
    return text, numbers, int(spent[1]), int(spent[2])


def peak(program, frames):
    done = subprocess.run(["/usr/bin/time", "-f", "%M", program, str(frames)], capture_output=True, text=True)
    return int(done.stderr.splitlines()[-1])


def measure(programs, frames, runs, core, counting):
    one = {who: counted(program, 1, core, counting) for who, program in programs.items()}
    many = [{who: counted(program, frames, core, counting) for who, program in programs.items()} for _ in range(runs)]
    rows = {}
    for who, program in programs.items():
        mine = [run[who] for run in many]
        if len({m[0] for m in mine}) != 1:
            sys.exit(f"{program}: two runs print different things")
        per_frame = [(min(m[1][i] for m in mine) - one[who][1][i]) / max(frames - 1, 1) for i in range(len(EVENTS))] if counting else None
        rows[who] = (mine[0][0], per_frame, min(m[2] for m in mine) / 1000, min(m[3] for m in mine) / 1000, peak(program, frames))
    return rows


def main():
    ask = argparse.ArgumentParser()
    ask.add_argument("names", nargs="*")
    ask.add_argument("--dream", default=str(ROOT / "target/fastrel/dream"))
    ask.add_argument("--runs", type=int, default=5)
    ask.add_argument("--frames", type=int)
    ask.add_argument("--core", default="7")
    ask.add_argument("--cpu", default="native")
    ask.add_argument("--keep", help="folder for the built programs")
    chosen = ask.parse_args()
    names = chosen.names or sorted(FRAMES)
    out = chosen.keep or tempfile.mkdtemp(prefix="frames-")
    os.makedirs(out, exist_ok=True)
    compile_all(names, out, os.path.abspath(chosen.dream), chosen.cpu)
    counting = counts()
    if not counting:
        print("instructions and cycles are not counted here: perf or the kernel refuses; ratios are of the mean time")
    print(f"{'each frame':<16}{'':<7}{'k instr':>10}{'k cycles':>10}{'mean us':>10}{'worst us':>10}{'faults':>8}{'peak kB':>9}{'ratio':>8}")
    ratios = {"clang": [], "rustc": []}
    with open("/tmp/frames.lock", "w") as lock:
        for name in names:
            fcntl.flock(lock, fcntl.LOCK_EX)
            core = "all" if name in ON_ALL_CORES else chosen.core
            rows = measure({who: f"{out}/{name}-{who}" for who in LANGUAGES}, chosen.frames or FRAMES.get(name, 60), chosen.runs, core, counting)
            fcntl.flock(lock, fcntl.LOCK_UN)
            for who, (text, counted_here, mean, worst, memory) in rows.items():
                by_cycles = counting and core != "all"
                ratio = rows["dream"][1][1] / counted_here[1] if by_cycles else rows["dream"][2] / mean
                if who in ratios:
                    ratios[who].append(ratio)
                same = "" if text == rows["dream"][0] else "  OTHER ANSWER"
                numbers = f"{counted_here[0] / 1000:>10.1f}{counted_here[1] / 1000:>10.1f}" if counting else f"{'-':>10}{'-':>10}"
                faults = f"{counted_here[2]:>8.1f}" if counting else f"{'-':>8}"
                print(f"{name if who == 'dream' else '':<16}{who:<7}{numbers}{mean:>10.1f}{worst:>10.1f}{faults}{memory:>9}{'' if who == 'dream' else f'{ratio:.2f}':>8}{same}", flush=True)
    for who, all_of in ratios.items():
        print(f"dream against {who}: geometric mean {math.exp(sum(map(math.log, all_of)) / len(all_of)):.2f}, behind by over 3% in {sum(r > 1.03 for r in all_of)} of {len(all_of)}")


main()
