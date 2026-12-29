import argparse, os, pathlib, shutil, subprocess, sys, tempfile
os.environ.setdefault("DREAM_VERIFY", "0")

HERE = pathlib.Path(__file__).resolve().parent


def run(*command, **more):
    done = subprocess.run([str(c) for c in command], capture_output=True, text=True, **more)
    if done.returncode:
        sys.exit(f"{' '.join(map(str, command))}\n{done.stdout}{done.stderr}")
    return done


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--dream", default=str(HERE.parent.parent / "target/fastrel/dream"))
    p.add_argument("--rounds", type=int, default=5)
    options = p.parse_args()
    dream = [str(pathlib.Path(options.dream).resolve()), "build", "--release", "--cpu=native", "--accept-assume"]
    with tempfile.TemporaryDirectory() as out:
        out = pathlib.Path(out)
        for f in HERE.iterdir():
            if f.is_file():
                shutil.copy(f, out)
        run("clang", "-O3", "-march=native", "host.c", "-o", "host_c", cwd=out)
        run("clang", "-O3", "-march=native", "-shared", "-fPIC", "plugin.c", "-o", "c0.so", cwd=out)
        run(*dream, "host.dream", "-o", "host_dream", cwd=out)
        run(*dream, "plugin.dream", "-o", "dream0.so", cwd=out)
        for kind in ("c", "dream"):
            for i in range(1, 8):
                shutil.copy(out / f"{kind}0.so", out / f"{kind}{i}.so")
        results = set()
        print(f"{'host':<8}{'plug-in':<8}{'us to load and unload':>26}{'ns for a call':>16}")
        for host in ("c", "dream"):
            for plugin in ("c", "dream"):
                best = [float("inf")] * 2
                for i in range(options.rounds * 10):
                    for at, (rounds, calls) in enumerate([(1, 0), (1, 100_000_000)][:1 + (i < options.rounds)]):
                        done = run(f"./host_{host}", plugin, rounds, calls, cwd=out)
                        results.add((at, done.stdout))
                        best[at] = min(best[at], float(done.stderr.split()[at]) * 1000 / (rounds * 8) if at == 0 else float(done.stderr.split()[1]) * 1e6 / calls)
                print(f"{host:<8}{plugin:<8}{best[0]:>26.1f}{best[1]:>16.2f}", flush=True)
        if len(results) != 2:
            sys.exit(f"the results differ: {results}")


if __name__ == "__main__":
    main()
