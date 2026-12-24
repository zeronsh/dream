import argparse, fcntl, glob, os, pathlib, resource, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
WORK = ["larson", "xmalloc", "cache_scratch", "cache_thrash", "sh6", "sh8", "mstress", "rptest", "alloc_test",
        "glibc_simple", "fragmentation", "nothing", "lists", "texts", "maps"]
GIVES = {"larson", "xmalloc", "cache_scratch", "sh8", "mstress", "rptest"}
PERF = (sorted(glob.glob("/usr/lib/linux-tools-*/perf")) or ["perf"])[-1]
FIELDS = ["ms", "Minstr", "faults", "peak", "rest"]


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (10 << 30, 10 << 30))


def build(command, **more):
    done = subprocess.run([str(c) for c in command], capture_output=True, text=True, **more)
    if done.returncode:
        sys.exit(f"{' '.join(map(str, command))}\n{done.stdout}{done.stderr}")


def once(command, library, counted):
    env = {k: v for k, v in os.environ.items() if k != "LD_PRELOAD"}
    if library:
        command = ["env", f"LD_PRELOAD={library}", *command]
    if counted:
        command = [PERF, "stat", "-x,", "-e", "instructions:u,page-faults", *command]
    try:
        done = subprocess.run(command, capture_output=True, text=True, env=env, preexec_fn=limits, timeout=30)
    except subprocess.TimeoutExpired:
        return None
    if done.returncode:
        return None
    if counted:
        rows = [line.split(",") for line in done.stderr.splitlines() if line.count(",") > 3]
        return [int(row[0]) if row[0].isdigit() else 0 for row in rows]
    nanos, most, now, _ = map(int, done.stdout.split())
    return [nanos / 1e6, most / 1024, now / 1024]


def measure(kinds, work, threads, rounds):
    best, counts = {}, {}
    for turn in range(rounds + 1):
        for kind, (program, library, how) in kinds.items():
            if how == "heap" and threads > 1 and work in GIVES or turn and best.get(kind, 0) is None:
                continue
            found = once([str(program), work, str(threads), *([how] if how else [])], library, turn == 0)
            if turn == 0:
                counts[kind], best[kind] = found, found and [float("inf")] * 3
            else:
                best[kind] = found and list(map(min, best[kind], found))
    return {k: None if best[k] is None else [best[k][0], counts[k][0] / 1e6, counts[k][1], *best[k][1:]] for k in best}


def shown(x):
    return f"{x:.0f}" if x >= 100 else f"{x:.1f}" if x >= 1 else f"{x:.2f}"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--dream", default=str(ROOT / "target/fastrel/dream"))
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--threads", type=int, nargs="+", default=[1, 2, 4, 8])
    p.add_argument("--work", nargs="+", default=WORK)
    p.add_argument("--kinds", nargs="+")
    p.add_argument("--fields", nargs="+", default=FIELDS)
    p.add_argument("--quiet", help="a file that is locked while a row is measured")
    options = p.parse_args()
    with tempfile.TemporaryDirectory() as out:
        out = pathlib.Path(out)
        build(["clang", "-O3", "-pthread", HERE / "sets.c", "-o", out / "c"])
        kinds = {}
        if not options.kinds or {"heap", "shared"} & set(options.kinds):
            build([options.dream, "build", "--release", "--accept-assume", HERE / "sets.dream", "-o", out / "dream"])
            kinds = {"heap": (out / "dream", "", "heap"), "shared": (out / "dream", "", "shared")}
        if options.kinds and "malloc" in options.kinds:
            build([options.dream, "build", "--release", "--accept-assume", HERE / "malloc.dream", "-o", out / "dream.so"])
            kinds["malloc"] = (out / "c", out / "dream.so", "")
        kinds["libc"] = (out / "c", "", "")
        for name in ("mimalloc", "jemalloc", "tcmalloc_minimal"):
            found = sorted(glob.glob(f"/usr/lib/*/lib{name}.so*"))
            if found:
                kinds[name.split("_")[0]] = (out / "c", found[0], "")
        kinds = {k: v for k, v in kinds.items() if not options.kinds or k in options.kinds}
        print(f"{'':<14}{'':>2} {'':<7}" + "".join(f"{k:>10}" for k in kinds))
        for work in options.work:
            for threads in options.threads:
                if work == "nothing" and threads not in (1, 8):
                    continue
                with open(options.quiet or os.devnull, "a") as lock:
                    if options.quiet:
                        fcntl.flock(lock, fcntl.LOCK_EX)
                    found = measure(kinds, work, threads, options.rounds)
                for i, field in enumerate(FIELDS):
                    if field in options.fields:
                        cells = ["-" if k not in found else "failed" if found[k] is None else shown(found[k][i]) for k in kinds]
                        print(f"{work:<14}{threads:>2} {field:<7}" + "".join(f"{c:>10}" for c in cells), flush=True)


if __name__ == "__main__":
    main()
