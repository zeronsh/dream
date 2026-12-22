import argparse, os, pathlib, re, statistics, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from common import BUILT, CLANG, GCC, HERE, LIBRARIES, OUTSIDE, build_all, dream_job, keep, shell

SOURCE = OUTSIDE / "src/awfy/benchmarks/C++/src"
TO = BUILT / "awfy"
INNER = {
    "Bounce": 1500, "CD": 250, "DeltaBlue": 12000, "Havlak": 1500, "Json": 100, "List": 1500, "Mandelbrot": 500, "NBody": 250000,
    "Permute": 1000, "Queens": 1000, "Richards": 100, "Sieve": 3000, "Storage": 1000, "Towers": 600,
}
FILES = [SOURCE / f for f in ("harness.cpp", "deltablue.cpp", "memory/object_tracker.cpp", "richards.cpp")]
SUITE = ["-O3", "-flto", "-march=native", "-ffp-contract=off", "-std=c++17"]


def main():
    ask = argparse.ArgumentParser()
    ask.add_argument("only", nargs="*")
    ask.add_argument("--iterations", type=int, default=10)
    ask.add_argument("--rounds", type=int, default=3)
    ask.add_argument("--build", action="store_true")
    ask.add_argument("--dream", action="store_true")
    a = ask.parse_args()
    TO.mkdir(parents=True, exist_ok=True)
    jobs = [("dream", dream_job(HERE / "awfy/harness.dream", TO / "dream"))]
    if a.build or not (TO / "clang").exists():
        jobs.append(("clang", [CLANG / "clang++", "-fuse-ld=lld", *SUITE, *FILES, "-o", TO / "clang"]))
        jobs.append(("gcc", [GCC / "g++", *SUITE, *FILES, "-o", TO / "gcc"]))
    if build_all(jobs) != {j[0] for j in jobs}:
        sys.exit(1)
    names = [n for n in INNER if not a.only or n in a.only]
    kinds = ["dream"] if a.dream else ["dream", "clang", "gcc"]
    rows = {}
    for n in names:
        times, peaks = {k: [] for k in kinds}, {}
        for r in range(a.rounds):
            for k in kinds[r % len(kinds):] + kinds[:r % len(kinds)]:
                inner = str(INNER[n])
                ok, text = shell(["/usr/bin/time", "-f", "peak %M", TO / k, n, str(a.iterations), inner], env={"LD_LIBRARY_PATH": LIBRARIES})
                found = [int(x) / 1000 for x in re.findall(r"iterations=1 runtime: (\d+)us", text)]
                if not ok or len(found) != a.iterations:
                    sys.exit(f"{n} by {k}: {text[-400:]}")
                times[k] += found
                peaks[k] = min(peaks.get(k, 1 << 40), int(text.rsplit("peak ", 1)[1]))
        rows[n] = {k: {"min": min(t), "median": statistics.median(t), "peak": peaks[k] / 1024} for k, t in times.items()}
        shown = "  ".join(f"{k} {min(t):9.3f} {statistics.median(t):9.3f} {peaks[k] / 1024:6.1f}M" for k, t in times.items())
        rival = min((min(times[k]) for k in kinds[1:]), default=0)
        print(f"{n:11} {shown}  {min(times['dream']) / rival if rival else 0:5.2f}", flush=True)
    if not a.dream:
        keep("awfy", rows)


main()
