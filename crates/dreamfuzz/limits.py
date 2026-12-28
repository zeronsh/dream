import concurrent.futures, os, pathlib, random, shutil, signal, subprocess, sys, tempfile, time
os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent / "limits"
LONGEST = float(os.environ.get("LONGEST") or 60)


def built(dream, mode, home):
    source, out = home / f"source{mode}", home / f"limits{mode}"
    shutil.copytree(HERE, source)
    done = subprocess.run([dream, "build", mode, "--no-cache", "-o", str(out), str(source / "limits.dream")], capture_output=True, text=True, env={**os.environ, "DREAM_DIAGNOSTICS": "text"})
    if done.returncode:
        sys.exit(f"limits.dream does not compile with {mode}\n{done.stderr[-3000:]}")
    return out


def waiting_for(run):
    said = []
    for thread in sorted(pathlib.Path(f"/proc/{run.pid}/task").iterdir()):
        try:
            said.append(f"{thread.name} {(thread / 'syscall').read_text().split()[0]} {(thread / 'stat').read_text().rpartition(')')[2].split()[0]}")
        except (OSError, IndexError):
            pass
    return "; ".join(said)


def ran(program, mode, seed):
    r = random.Random(seed)
    kind, cores = r.choice(["exact", "exact", "exact", "timed", "streams"]), r.choice([1, 2, 3, 4, 4, 8])
    if kind == "exact":
        cores, depth = r.choice([0, cores, cores]), r.choice([2, 3, 4, 5, 6, 8])
        words = [kind, seed, cores, r.choice([1, 30, 3000]) * (2 if depth < 5 else 1) // (3 if mode == "--debug" else 1) + 1, depth]
    else:
        words = [kind, seed, cores, r.choice([1, 8, 100, 600]) if kind == "timed" else r.choice([1, 2, 8, 40]), r.choice([2, 3, 4, 5])]
    name = f"{mode} {' '.join(map(str, words))}"
    run = subprocess.Popen([program, *map(str, words)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    start = time.time()
    try:
        out, err = run.communicate(timeout=LONGEST)
    except subprocess.TimeoutExpired:
        asleep = waiting_for(run)
        os.killpg(run.pid, signal.SIGKILL)
        run.communicate()
        return name, f"no end after {LONGEST:.0f} s: {asleep}", time.time() - start
    if run.returncode or not out.startswith("right"):
        return name, f"{run.returncode}: {(out + err).strip()[-300:]}", time.time() - start
    return name, "", time.time() - start


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: limits.py COMPILER [SECONDS] [SEED], with MODES=-O,--small,--debug JOBS=COUNT PROGRAMS=COUNT LONGEST=SECONDS")
    dream = str(pathlib.Path(sys.argv[1]).resolve())
    seconds, seed = float(sys.argv[2]) if len(sys.argv) > 2 else 60, int(sys.argv[3]) if len(sys.argv) > 3 else random.randrange(1 << 30)
    home = pathlib.Path(tempfile.mkdtemp(prefix="dream-limits-"))
    modes = (os.environ.get("MODES") or "-O,--small,--debug").split(",")
    jobs, count = int(os.environ.get("JOBS") or 4), int(os.environ.get("PROGRAMS") or 1 << 60)
    right, wrong, slowest = 0, 0, (0, "")
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        programs = dict(zip(modes, pool.map(lambda m: built(dream, m, home), modes)))
        until, at, waiting = time.time() + seconds, seed, set()
        while waiting or time.time() < until and at < seed + count:
            while len(waiting) < jobs and time.time() < until and at < seed + count:
                waiting.add(pool.submit(ran, programs[modes[at % len(modes)]], modes[at % len(modes)], at))
                at += 1
            done, waiting = concurrent.futures.wait(waiting, return_when=concurrent.futures.FIRST_COMPLETED)
            for x in done:
                name, fault, took = x.result()
                right, wrong, slowest = right + (not fault), wrong + bool(fault), max(slowest, (took, name))
                if fault:
                    print(f"WRONG {name}: {fault}", flush=True)
    shutil.rmtree(home, ignore_errors=True)
    print(f"seed {seed}: {right} right, {wrong} WRONG; the slowest took {slowest[0]:.1f} s ({slowest[1]})")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
