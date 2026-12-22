import argparse, pathlib, subprocess, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from common import BUILT, CLANG, GCC, HERE, OUTSIDE, RUST, ZIG, Entry, build_all, dream_job, keep, race

SOURCE = OUTSIDE / "src/plb2/src"
TO = BUILT / "plb2"
TASKS = ["nqueen", "matmul", "sudoku", "bedcov"]
C = ["-O3", "-fwrapv", "-flto"]


def jobs_and_entries():
    jobs, entries = [], {t: [] for t in TASKS}

    def add(task, name, language, source, job, tag, env=None):
        to = TO / name
        jobs.append((name, [*job, to], {"env": env or {}, "cwd": TO}))
        entries[task].append(Entry(name, language, [to], source, tag=tag))

    for t in TASKS:
        plain = HERE / f"plb2/{t}.dream"
        for tag, cpu in (("suite", "x86-64-v3"), ("native", "native")):
            add(t, f"{t}-dream-{tag}", "Dream", plain, dream_job(plain, "x", cpu)[:-1], tag)
            more = [] if tag == "suite" else ["-march=native"]
            c = SOURCE / f"c/{t}.c"
            add(t, f"{t}-clang-{tag}", "C clang", c, [CLANG / "clang", "-fuse-ld=lld", *C, *more, c, "-o"], tag)
            add(t, f"{t}-gcc-{tag}", "C gcc", c, [GCC / "gcc", *C, *more, c, "-o"], tag)
            r = SOURCE / f"rust/{t}.rs"
            native = ["-C", "lto", "-C", "target-cpu=native"] if tag == "native" else []
            add(t, f"{t}-rust-{tag}", "Rust", r, ["rustc", "-C", "debuginfo=0", "-C", "opt-level=3", *native, r, "-o"], tag, RUST)
            z = OUTSIDE / f"patched/plb2/zig/{t}.zig"
            if z.exists():
                name = f"{t}-zig-{tag}"
                cpu = "native" if tag == "native" else "baseline"
                jobs.append((name, [ZIG, "build-exe", "-OReleaseFast", f"-mcpu={cpu}", z, f"-femit-bin={TO / name}", "--global-cache-dir", TO / "zig-cache", "--cache-dir", TO / "zig-cache"], {"cwd": TO}))
                entries[t].append(Entry(name, "Zig", [TO / name], z, tag=tag))
    return jobs, entries


def main():
    ask = argparse.ArgumentParser()
    ask.add_argument("only", nargs="*")
    ask.add_argument("--rounds", type=int, default=5)
    ask.add_argument("--budget", type=float, default=60)
    ask.add_argument("--build", action="store_true")
    a = ask.parse_args()
    TO.mkdir(parents=True, exist_ok=True)
    jobs, entries = jobs_and_entries()
    good = build_all([j for j in jobs if a.build or "-dream-" in j[0] or not (TO / j[0]).exists()])
    for t in a.only or TASKS:
        runs = [e for e in entries[t] if e.name in good or (TO / e.name).exists()]
        said = {}
        for e in runs:
            if a.build:
                said[e.name] = subprocess.run(e.command, capture_output=True).stdout
        for e in runs:
            if a.build and said[e.name] != said[f"{t}-clang-suite"]:
                print(f"{e.name} writes something else than the C program", file=sys.stderr)
        race(runs, a.rounds, a.budget)
        rows = sorted((e.row() for e in runs), key=lambda r: r["min"])
        for r in rows:
            print(f"{r['name']:24} {r['min']:7.3f} {r['median']:7.3f} {r['cpu']:7.3f} {r['peak']:7.1f}M {r['size']:7.0f}k {r['lines']:4}" + ("  failed" if r["wrong"] else ""), flush=True)
        keep("plb2", {t: rows})


main()
