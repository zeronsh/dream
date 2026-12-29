import argparse, glob, os, pathlib, subprocess, sys, tempfile, time
os.environ.setdefault("DREAM_VERIFY", "0")

HERE = pathlib.Path(__file__).resolve().parent
WORK = ["trees", "mixed", "given_away", "growing", "checked", "short_lived"]


def run(*command, **more):
    done = subprocess.run([str(c) for c in command], capture_output=True, text=True, **more)
    if done.returncode:
        sys.exit(f"{' '.join(map(str, command))}\n{done.stdout}{done.stderr}")
    return done


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--dream", default=str(HERE.parent.parent / "target/fastrel/dream"))
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--threads", type=int, nargs="+", default=[1, 4])
    options = p.parse_args()
    with tempfile.TemporaryDirectory() as out:
        out = pathlib.Path(out)
        run("clang", "-O3", "-pthread", HERE / "use.c", "-o", out / "use")
        run(options.dream, "build", "--release", "--accept-assume", HERE / "malloc.dream", "-o", out / "dream.so")
        kinds = {"dream": str(out / "dream.so"), "libc": ""}
        for name in ("mimalloc", "jemalloc", "tcmalloc_minimal"):
            found = sorted(glob.glob(f"/usr/lib/*/lib{name}.so*"))
            if found:
                kinds[name.split("_")[0]] = found[0]
        print(f"{'ms and MB':<16}{'threads':>8}" + "".join(f"{k:>18}" for k in kinds))
        for work in WORK:
            for threads in options.threads:
                best = {k: [float("inf")] * 2 for k in kinds}
                for _ in range(options.rounds):
                    for kind, library in kinds.items():
                        start = time.perf_counter()
                        done = run(out / "use", work, threads, env={**os.environ, "LD_PRELOAD": library})
                        found = [(time.perf_counter() - start) * 1000, int(done.stdout) / 1024]
                        best[kind] = list(map(min, best[kind], found))
                print(f"{work:<16}{threads:>8}" + "".join(f"{ms:>11.0f}{mb:>7.0f}" for ms, mb in best.values()), flush=True)


if __name__ == "__main__":
    main()
