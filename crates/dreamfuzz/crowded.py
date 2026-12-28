import concurrent.futures, os, pathlib, random, resource, shutil, signal, subprocess, sys, tempfile, threading, time

from connections import closed_sockets_are_cut_off
os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent / "crowded"
LONGEST = float(os.environ.get("LONGEST") or 60)
KINDS = (os.environ.get("KINDS") or "moved,beside,closing,full,busy").split(",")
HELD, LATEST = 300, int(os.environ.get("LATEST") or 150)


def built(dream, mode, home):
    source, out = home / f"source{mode}", home / f"crowded{mode}"
    shutil.copytree(HERE, source)
    done = subprocess.run([dream, "build", mode, "--no-cache", "-o", str(out), str(source / "crowded.dream")], capture_output=True, text=True, env={**os.environ, "DREAM_DIAGNOSTICS": "text"})
    if done.returncode:
        sys.exit(f"crowded.dream does not compile with {mode}\n{done.stderr[-3000:]}")
    return out


def waiting_for(run):
    said = []
    for thread in sorted(pathlib.Path(f"/proc/{run.pid}/task").iterdir()):
        try:
            said.append(f"{thread.name} {(thread / 'syscall').read_text().split()[0]} {(thread / 'stat').read_text().rpartition(')')[2].split()[0]}")
        except (OSError, IndexError):
            pass
    return "; ".join(said)


def feed(run, seed):
    r, at = random.Random(seed), 0
    try:
        while run.poll() is None:
            n = r.choice([1, 5, 200])
            run.stdin.write(bytes((i * 7 + i // 251) & 255 for i in range(at, at + n)))
            run.stdin.flush()
            at += n
            time.sleep(r.random() * 0.004)
    except (OSError, ValueError):
        pass


def ran(program, mode, seed, leaving):
    r = random.Random(seed)
    kind, cores, handles = r.choice(KINDS), r.choice([1, 1, 2, 3, 4, 8, 24]), None
    if kind == "moved":
        words = [r.choice([1, 2, 8, 30]), r.choice([300, 20000, 60000])]
    elif kind == "beside":
        words = [r.choice([1, 2, 5]), r.choice([5, 30, 100])]
    elif kind == "closing":
        words = [r.choice([1, 2, 4, 16]), r.choice([10, 50])]
    elif kind == "full":
        words = [r.choice([10, 40, 100, 300]), r.choice([50, 300, 1000])]
        handles = r.randrange(16, 3 * cores + 60)
    else:
        words = [r.choice([3, 12, 40]), r.randrange(1, cores + 1) if cores < 8 else r.choice([1, 2, 3])]
    words = [kind, seed, cores, *words]
    name = f"{mode} {' '.join(map(str, words))}" + (f" with {handles} handles" if handles else "")
    words.append(leaving)
    limits = (lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (handles, handles))) if handles else None
    run = subprocess.Popen([program, *map(str, words)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True, preexec_fn=limits)
    start = time.time()
    if kind == "beside":
        threading.Thread(target=feed, args=(run, seed), daemon=True).start()
    asleep, end = "", threading.Event()

    def stop():
        nonlocal asleep
        if not end.wait(LONGEST):
            asleep = waiting_for(run) or "all threads gone"
            os.killpg(run.pid, signal.SIGKILL)

    watcher = threading.Thread(target=stop, daemon=True)
    watcher.start()
    said = run.stdout.read().decode(errors="replace").strip()
    run.wait()
    end.set()
    watcher.join()
    took = time.time() - start
    if asleep:
        return name, f"no end after {LONGEST:.0f} s: {asleep}", took
    if run.returncode or not said.startswith("right"):
        return name, f"{run.returncode}: {said[-300:]}", took
    late = int(said.split()[1])
    if kind == "busy" and late > LATEST:
        return name, f"a connection waited {late} ms beside a task that computed for {HELD} ms", took
    return name, "", took


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: crowded.py COMPILER [SECONDS] [SEED], with MODES=-O,--small,--debug JOBS=COUNT PROGRAMS=COUNT LONGEST=SECONDS LATEST=MILLISECONDS KINDS=moved,beside,closing,full,busy")
    dream = str(pathlib.Path(sys.argv[1]).resolve())
    seconds, seed = float(sys.argv[2]) if len(sys.argv) > 2 else 60, int(sys.argv[3]) if len(sys.argv) > 3 else random.randrange(1 << 30)
    home = pathlib.Path(tempfile.mkdtemp(prefix="dream-crowded-"))
    modes = (os.environ.get("MODES") or "-O,--small,--debug").split(",")
    jobs, count = int(os.environ.get("JOBS") or 4), int(os.environ.get("PROGRAMS") or 1 << 60)
    right, wrong, slowest = 0, 0, (0, "")
    leaving = "stays" if closed_sockets_are_cut_off() else "leaves"
    if leaving == "stays":
        print("SKIPPED: crowded.py, whether a listener that is closed refuses at once, and whether each of 20 connections after a crowd is answered at its first try: this machine drops what no open socket sends (a rule of its packet filter does), so nobody hears a refusal, and a port that is used again finds the old connection", flush=True)
    crowd = pathlib.Path("/proc/sys/net/netfilter/nf_conntrack_count")
    most = pathlib.Path("/proc/sys/net/netfilter/nf_conntrack_max")

    def has_room():
        try:
            return int(crowd.read_text()) < int(most.read_text()) // 2
        except (OSError, ValueError):
            return True

    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        programs = dict(zip(modes, pool.map(lambda m: built(dream, m, home), modes)))
        until, at, waiting = time.time() + seconds, seed, set()
        while waiting or time.time() < until and at < seed + count:
            while len(waiting) < jobs and time.time() < until and at < seed + count:
                while not has_room():
                    time.sleep(1)
                waiting.add(pool.submit(ran, programs[modes[at % len(modes)]], modes[at % len(modes)], at, leaving))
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
