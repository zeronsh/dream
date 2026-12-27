import collections, concurrent.futures, os, pathlib, random, re, shutil, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent / "large"
KINDS = os.environ["KINDS"].split(",") if os.environ.get("KINDS") else ["heap"] * 4 + ["arena"] * 2 + ["shared"] * 2 + ["sharedarena"] * 2 + ["together"] * 3 + ["apart"] * 2 + ["handed", "sent", "rounds", "sharedrounds", "growing"]
SIZES = [(300_000, 400, 4), (3_000_000, 300, 4), (30_000_000, 150, 4), (120_000_000, 60, 3), (400_000_000, 30, 1)]
MODES = {"-O": 1, "--small": 1, "--debug": 0.3, "arm": 0.15}
KEPT_WITH_DEBUG = 200
MOST_MEMORY = int(os.environ.get("MOST_MEMORY") or 3 << 30)


def finished(command, folder):
    with open(folder / "said", "wb") as said:
        run = subprocess.Popen(command, cwd=folder, stdout=said, stderr=said, start_new_session=True)
        most, end = 0, time.time() + 600
        while run.poll() is None:
            time.sleep(0.02)
            try:
                most = max(most, int(pathlib.Path(f"/proc/{run.pid}/statm").read_text().split()[1]) * 4096)
            except (OSError, IndexError):
                continue
            if most > MOST_MEMORY or time.time() > end:
                run.kill()
                run.wait()
                return "too much memory" if most > MOST_MEMORY else "no end", "", most
    return run.returncode, (folder / "said").read_text(errors="replace"), most


def built(dream, mode, home):
    way = ["-O", "--target=aarch64-linux"] if mode == "arm" else [mode]
    out = home / f"large{mode}"
    done = subprocess.run([dream, "build", *way, "--no-cache", "--accept-assume", "-o", str(out), str(HERE / "large.dream")], capture_output=True, text=True, env={**os.environ, "DREAM_DIAGNOSTICS": "text"})
    if done.returncode:
        sys.exit(f"large.dream does not compile with {mode}\n{done.stderr[-3000:]}")
    return out


def ran(program, mode, seed, home):
    r = random.Random(seed)
    kind = r.choice(KINDS)
    bytes, steps, _ = r.choices(SIZES, [s[2] for s in SIZES])[0]
    steps = max(8, int(steps * MODES[mode]))
    if "peak" in kind:
        bytes = 200_000_000
    if "rounds" in kind or kind == "growing":
        bytes, steps = min(bytes, 30_000_000), min(steps, 150)
    folder = home / str(seed)
    folder.mkdir()
    command = [*(["qemu-aarch64"] if mode == "arm" else []), str(program), kind, str(seed), str(steps), str(bytes)]
    code, said, most = finished(command, folder)
    shutil.rmtree(folder)
    numbers = [int(n) for n in re.findall(r"(?:held|resident|emptied|ended) (\d+)", said)]
    grown = [int(n) for n in said.split()[2:]] if said.startswith("right rounds") else []
    if grown and max(grown[-3:]) > max(1.3 * max(grown[3:-3]) + 8, KEPT_WITH_DEBUG if mode == "--debug" else 0):
        code = f"memory grows from round to round: {grown} MB"
    if "peak" in kind:
        numbers = [1024 * n for n in map(int, re.findall(r"(?:held|top|emptied|later) (\d+)", said))]
        if os.environ.get("SHOW"):
            print(f"{kind} {seed}: {said.strip()}", flush=True)
    if grown:
        numbers = [0, 0, max(grown) * 1024, grown[-1] * 1024]
    return code == 0 and said.startswith("right"), f"{mode} {kind} {seed} {steps} {bytes}", kind, bytes, numbers, f"{code}: {said.strip()[-300:]}"


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: large.py COMPILER [SECONDS] [SEED], with MODES=-O,--small,--debug,arm JOBS=COUNT PROGRAMS=COUNT KINDS=peak,sharedpeak,rounds,.. SHOW=1")
    dream = str(pathlib.Path(sys.argv[1]).resolve())
    seconds, seed = float(sys.argv[2]) if len(sys.argv) > 2 else 60, int(sys.argv[3]) if len(sys.argv) > 3 else random.randrange(1 << 30)
    home = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-large-"))
    home.mkdir(parents=True, exist_ok=True)
    modes = (os.environ.get("MODES") or "-O,--small,--debug").split(",")
    jobs, count = int(os.environ.get("JOBS") or 4), int(os.environ.get("PROGRAMS") or 1 << 60)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        programs = dict(zip(modes, pool.map(lambda m: built(dream, m, home), modes)))
        until, at, right, wrong, kept, waiting = time.time() + seconds, seed, collections.Counter(), 0, collections.defaultdict(list), set()
        while waiting or time.time() < until and at < seed + count:
            while len(waiting) < jobs and time.time() < until and at < seed + count:
                mode = modes[at % len(modes)]
                waiting.add(pool.submit(ran, programs[mode], mode, at, home))
                at += 1
            done, waiting = concurrent.futures.wait(waiting, return_when=concurrent.futures.FIRST_COMPLETED)
            for x in done:
                is_right, name, kind, bytes, numbers, said = x.result()
                right[kind] += is_right
                wrong += not is_right
                if is_right:
                    kept[kind, bytes].append((*numbers, name))
                else:
                    print(f"WRONG {name}: {said}", flush=True)
    shutil.rmtree(home, ignore_errors=True)
    for (kind, bytes), all in sorted(kept.items()):
        if os.environ.get("SHOW"):
            print(f"{kind} {bytes}: {len(all)} runs, most held {max(n[0] for n in all) // 1024} MB, emptied {max(n[2] for n in all) // 1024} MB ({max(all, key=lambda n: n[2])[4]}), ended {max(n[3] for n in all) // 1024} MB ({max(all, key=lambda n: n[3])[4]})")
    print(f"seed {seed}: {sum(right.values())} right, {wrong} WRONG; " + ", ".join(f"{k} {n}" for k, n in right.most_common()))
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
