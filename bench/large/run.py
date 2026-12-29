import argparse, concurrent.futures, os, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent / "expert"))
from run import find_perf, measure
os.environ.setdefault("DREAM_VERIFY", "0")

PROGRAMS = {
    "database": (HERE / "database.dream", HERE / "database.rs", []),
    "bytecode_vm": (ROOT / "examples/bytecode_vm.dream", HERE / "bytecode_vm.rs", [str(HERE / "bytecode_vm.txt")]),
}


def build(job):
    done = subprocess.run(job, capture_output=True, text=True)
    if done.returncode:
        sys.exit(f"{' '.join(map(str, job))}\n{done.stdout}{done.stderr}")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("pattern", nargs="?", default="")
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--dream", default=str(ROOT / "target/fastrel/dream"))
    options = p.parse_args()
    names = [n for n in PROGRAMS if re.search(options.pattern, n)]
    perf = find_perf()
    with tempfile.TemporaryDirectory() as out:
        jobs = []
        for n in names:
            dream, rust, _ = PROGRAMS[n]
            jobs.append([options.dream, "build", "--release", "--no-cache", "--cpu=native", dream, "-o", f"{out}/{n}.dream"])
            jobs.append(["rustc", "--edition=2024", "-O", "-Ctarget-cpu=native", rust, "-o", f"{out}/{n}.rust"])
        with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
            list(pool.map(build, jobs))
        print(f"{'program':<14}{'lines':>7}{'M instr':>9}{'Rust':>9}{'':>7}{'M cycles':>10}{'Rust':>9}{'':>7}{'misses':>9}{'Rust':>8}{'MB':>9}{'Rust':>8}")
        for n in names:
            best = {}
            for _ in range(options.rounds):
                for kind in ["dream", "rust"]:
                    found = measure(perf, f"{out}/{n}.{kind}", PROGRAMS[n][2])
                    best[kind] = [min(a, b) for a, b in zip(best.get(kind, found), found)]
            if pathlib.Path(f"{out}/{n}.dream.out").read_bytes() != pathlib.Path(f"{out}/{n}.rust.out").read_bytes():
                sys.exit(f"{n}: the results differ")
            d, r = best["dream"], best["rust"]
            lines = PROGRAMS[n][0].read_text().count("\n")
            print(f"{n:<14}{lines:>7}{d[0] / 1e6:>9.0f}{r[0] / 1e6:>9.0f}{d[0] / r[0]:>7.2f}{d[1] / 1e6:>10.0f}{r[1] / 1e6:>9.0f}{d[1] / r[1]:>7.2f}"
                  f"{d[2] / 1e6:>9.2f}{r[2] / 1e6:>8.2f}{d[3]:>9.1f}{r[3]:>8.1f}", flush=True)


if __name__ == "__main__":
    main()
