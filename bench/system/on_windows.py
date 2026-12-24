import argparse, os, pathlib, re, shutil, subprocess, sys, tempfile, time

import run

HERE = pathlib.Path(__file__).resolve().parent
KINDS = ["dream", "c"]
OTHER_REPS = {
    "stat_open": 20000, "open_close": 5000, "stat": 10000, "stat_missing": 10000, "load_small": 3000, "save_small": 1000, "copy_small": 500,
    "create_remove": 1000, "rename": 1000, "folder": 1000, "walk": 10, "list": 50, "run_true": 20, "start_true": 20, "capture_echo": 20,
    "parallel": 1000, "tcp_accept": 500, "tcp_echo": 1500, "udp_echo": 2000, "cat": 1500, "error_lines": 20000,
}


def make(out, dream):
    jobs = [
        [dream, "build", "--release", "--no-cache", "--target=x86_64-windows", "system.dream", "-o", f"{out}/dream.exe"],
        ["x86_64-w64-mingw32-gcc", "-O2", "-s", "windows.c", "-o", f"{out}/c.exe", "-lws2_32", "-lsynchronization"],
        *([dream, "build", "--release", "--no-cache", "--target=x86_64-windows", f"start/{n}.dream", "-o", f"{out}/dream.{n}.exe"] for n in run.START),
        *(["x86_64-w64-mingw32-gcc", "-O2", "-s", f"start/libc_{n}.c", "-o", f"{out}/c.{n}.exe"] for n in run.START),
    ]
    for job in jobs:
        done = subprocess.run(job, cwd=HERE, capture_output=True, text=True)
        if done.returncode:
            sys.exit(f"{' '.join(job)}\n{done.stdout}{done.stderr}")


def timed(command):
    begun = time.perf_counter_ns()
    done = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    if done.returncode:
        return None
    return time.perf_counter_ns() - begun


def measure(programs, names, rounds):
    with tempfile.TemporaryDirectory() as place:
        folder = f"{place}/files"
        run.prepare(pathlib.Path(folder))
        for name, source in [("true", "c.empty.exe"), ("echo", "c.hello.exe")]:
            shutil.copy(programs / source, f"{folder}/{name}.exe")
        os.environ["PATH"] = os.pathsep.join([str(pathlib.Path(folder)), os.environ["PATH"]])
        rows = []
        for name in names:
            reps, least = OTHER_REPS.get(name, run.REPS[name]), {}
            for _ in range(rounds):
                for kind in KINDS:
                    for n in (1, reps + 1):
                        took = timed([f"{programs}/{kind}.exe", name, str(n), folder])
                        if took is not None:
                            least[kind, n] = min(took, least.get((kind, n), took))
            cost = {k: (least[k, reps + 1] - least[k, 1]) / reps for k in KINDS if (k, reps + 1) in least and (k, 1) in least}
            rows.append((name, cost))
        for name in run.START:
            least = {}
            for _ in range(rounds * 10):
                for kind in KINDS:
                    took = timed([f"{programs}/{kind}.{name}.exe"])
                    least[kind] = min(took or 1 << 60, least.get(kind, 1 << 60))
            rows.append((f"start {name}", least))
    ratio = lambda r: r[1]["dream"] / max(r[1]["c"], 0.1) if len(r[1]) == 2 else 0
    print(f"{'operation':<14}{'ns: dream':>12}{'C':>12}{'ratio':>7}")
    for r in sorted(rows, key=ratio, reverse=True):
        shown = [run.short(r[1][k]) if k in r[1] else "-" for k in KINDS]
        print(f"{r[0]:<14}{shown[0]:>12}{shown[1]:>12}{ratio(r):>7.2f}")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("action", choices=["make", "measure"])
    p.add_argument("programs", type=pathlib.Path)
    p.add_argument("pattern", nargs="?", default="")
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--dream", default=str(run.ROOT / "target/fastrel/dream"))
    o = p.parse_args()
    if o.action == "make":
        o.programs.mkdir(parents=True, exist_ok=True)
        make(o.programs.resolve(), o.dream)
    else:
        measure(o.programs.resolve(), [n for n in run.REPS if re.search(o.pattern, n) and n != "request"], o.rounds)


main()
